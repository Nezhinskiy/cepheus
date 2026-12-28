---------------------------------- MODULE Watch ----------------------------------
(* A watch over the wire, its first answer, and how it resumes (server/watch.ml, server/live.ml, server/core.ml,
   cesia/native/conn.ml).

   The server writes groups 1, 2, ...; A[k] is the question's answer at group k, any set of rows, chosen when group k
   is written; Touched[k] says that group k changed a fact of the question's patterns, which every group that changes
   the answer does (a group may touch and leave the answer as it was). The server's ring of recent changes covers the
   groups after RingFrom, and forgets old ones at any moment.

   The hub evaluates the groups after they are written, one after the other, late or at once: Hub is the last it
   evaluated, and its answers and changes are those of that state. A write is answered without waiting for the hub.
   So a Watch waits until the hub holds every group written when it was asked (asked): its first message is never
   older than a write answered before. A program that joins a watch it already has asks again in the same way
   (Rewatch): the rows it holds may be older than a write it was just told of.

   The program watches over one connection at a time: each Watch takes a new id, and carries From, the group of the
   last message it applied (0 for none). The server answers Same(g) when it can tell that nothing the question reads
   changed since From (From is covered by the ring and no group after it touches the question), else Answer(g, A[g]);
   then a Change after each group that changes the answer: the rows added and removed. A watch may fall behind: the
   server ends it (Lagging) and the program watches again from its group, on the same connection. The connection may
   break at any moment: what was in flight is lost, and the program watches again on a new one. The program may also
   stop a watch and start it again at once (Unwatch then Watch, without waiting): the old watch's messages still in
   flight then come after the new Watch was sent, and are dropped by their id.

   Checked (tools/tlc.sh): the program's rows are always the answer at the group of its last message (no gap, no
   duplicate), the groups of the messages it applies never go back, and the first message of each Watch holds every
   group written when it was asked. Each variant drops one part of the rule and
   must break: Same without the touches (NoTouch), Same for a From the ring does not cover (NoRing), a Watch taken
   before the hub holds what was written when it was asked (NoWait). (Taking the old
   watch's messages too is harmless here: one connection keeps their order, and they all come before the new watch's
   first message, so the id is a convenience of the package, not a part of the rule.) *)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Rows, MaxGroup, MaxIds, Variant

VARIABLES
  g,        \* the newest group
  Hub,      \* the last group the hub evaluated
  A,        \* the answer at each group
  Touched,  \* each group touches the question
  RingFrom, \* the ring holds the changes after this group
  net,      \* the current connection, server to program: messages in order
  req,      \* the current connection, program to server: the Watch not yet read, or <<>>
  sub,      \* the server's watch on the current connection: its id, 0 for none
  ids,      \* ids given so far
  cur,      \* the id of the program's watch
  R,        \* the program's rows
  G,        \* the group of its last message
  started,  \* it has applied an answer
  back,     \* a message went back in time: must stay FALSE
  asked,    \* the newest group when the program's watch was asked, -1 once its first message came
  old       \* a first message was older than a group written when its Watch was asked: must stay FALSE

vars == <<g, Hub, A, Touched, RingFrom, net, req, sub, ids, cur, R, G, started, back, asked, old>>

Msg(id, kind, grp, rows, add, rem) == [id |-> id, kind |-> kind, grp |-> grp, rows |-> rows, add |-> add, rem |-> rem]

Init ==
  /\ g = 0
  /\ Hub = 0
  /\ A = [k \in 0..MaxGroup |-> {}]
  /\ Touched = [k \in 0..MaxGroup |-> FALSE]
  /\ RingFrom = 0
  /\ net = <<>>
  /\ ids = 1
  /\ cur = 1
  /\ req = <<[id |-> 1, from |-> 0, at |-> 0]>>
  /\ sub = 0
  /\ R = {}
  /\ G = 0
  /\ started = FALSE
  /\ back = FALSE
  /\ asked = 0
  /\ old = FALSE

(* a group written, and answered: its answer, and whether it touches the question (it must when the answer changes) *)
Write ==
  /\ g < MaxGroup
  /\ \E a \in SUBSET Rows, t \in BOOLEAN :
       /\ (a # A[g]) => t
       /\ A' = [A EXCEPT ![g + 1] = a]
       /\ Touched' = [Touched EXCEPT ![g + 1] = t]
  /\ g' = g + 1
  /\ UNCHANGED <<Hub, RingFrom, net, req, sub, ids, cur, R, G, started, back, asked, old>>

(* the hub evaluates the next group; its watch sends the change, if any *)
Evaluate ==
  /\ Hub < g
  /\ Hub' = Hub + 1
  /\ net' = IF sub # 0 /\ A[Hub + 1] # A[Hub]
             THEN Append(net, Msg(sub, "change", Hub + 1, {}, A[Hub + 1] \ A[Hub], A[Hub] \ A[Hub + 1])) ELSE net
  /\ UNCHANGED <<g, A, Touched, RingFrom, req, sub, ids, cur, R, G, started, back, asked, old>>

(* the ring forgets old changes *)
Forget ==
  /\ RingFrom < Hub
  /\ RingFrom' = RingFrom + 1
  /\ UNCHANGED <<g, Hub, A, Touched, net, req, sub, ids, cur, R, G, started, back, asked, old>>

(* the rule of Live.subscribe *)
CanSame(n) ==
  /\ n > 0
  /\ n <= Hub
  /\ (Variant = "NoRing" \/ n >= RingFrom)
  /\ (Variant = "NoTouch" \/ \A k \in (n + 1)..Hub : (Variant = "NoRing" /\ k <= RingFrom) \/ ~Touched[k])

(* the server reads the Watch, once its hub holds what was written when it was asked (Watch.hub): its first message *)
Subscribe ==
  /\ req # <<>>
  /\ (Variant = "NoWait" \/ Hub >= Head(req).at)
  /\ LET w == Head(req) IN
       /\ sub' = w.id
       /\ net' = Append(net, IF CanSame(w.from) THEN Msg(w.id, "same", Hub, {}, {}, {}) ELSE Msg(w.id, "answer", Hub, A[Hub], {}, {}))
  /\ req' = Tail(req)
  /\ UNCHANGED <<g, Hub, A, Touched, RingFrom, ids, cur, R, G, started, back, asked, old>>

(* the watch falls behind: its queue is dropped, the server ends it *)
Lag ==
  /\ sub # 0
  /\ net' = Append(net, Msg(sub, "lagging", 0, {}, {}, {}))
  /\ sub' = 0
  /\ UNCHANGED <<g, Hub, A, Touched, RingFrom, req, ids, cur, R, G, started, back, asked, old>>

NewWatch == /\ ids < MaxIds
            /\ ids' = ids + 1
            /\ cur' = ids + 1
            /\ asked' = g

(* the connection breaks: everything in flight is lost; the program watches again on a new one *)
Break ==
  /\ NewWatch
  /\ net' = <<>>
  /\ sub' = 0
  /\ req' = <<[id |-> ids + 1, from |-> IF started THEN G ELSE 0, at |-> g]>>
  /\ UNCHANGED <<g, Hub, A, Touched, RingFrom, R, G, started, back, old>>

(* the program stops its watch and starts it again at once: Unwatch then Watch, without waiting; so does a fiber that
   joins a watch the program has, for an answer as new as the writes it knows of *)
Rewatch ==
  /\ NewWatch
  /\ req' = Append(req, [id |-> ids + 1, from |-> IF started THEN G ELSE 0, at |-> g])
  /\ sub' = 0
  /\ UNCHANGED <<g, Hub, A, Touched, RingFrom, net, R, G, started, back, old>>

(* the program applies the next message (conn.ml's deliver) *)
Receive ==
  /\ net # <<>>
  /\ LET m == Head(net) IN
       IF m.id # cur THEN UNCHANGED <<ids, cur, req, R, G, started, back, asked, old>>
       ELSE IF m.kind = "lagging" THEN
         /\ NewWatch
         /\ req' = Append(req, [id |-> ids + 1, from |-> IF started THEN G ELSE 0, at |-> g])
         /\ UNCHANGED <<R, G, started, back, old>>
       ELSE
         /\ back' = (back \/ m.grp < G \/ (m.kind = "change" /\ m.grp = G))
         /\ R' = CASE m.kind = "answer" -> m.rows
                   [] m.kind = "same" -> R
                   [] m.kind = "change" -> (R \ m.rem) \cup m.add
         /\ G' = m.grp
         /\ started' = (started \/ m.kind = "answer")
         /\ old' = (old \/ (asked >= 0 /\ m.grp < asked))
         /\ asked' = -1
         /\ UNCHANGED <<ids, cur, req>>
  /\ net' = Tail(net)
  /\ UNCHANGED <<g, Hub, A, Touched, RingFrom, sub>>

Next == Write \/ Evaluate \/ Forget \/ Subscribe \/ Lag \/ Break \/ Rewatch \/ Receive

Spec == Init /\ [][Next]_vars

(* the program's rows are the answer at its group, and its groups never go back *)
RowsRight == started => R = A[G]
NoBack == ~back

(* a Watch's first message holds every group written when it was asked *)
FirstNew == ~old
==================================================================================
