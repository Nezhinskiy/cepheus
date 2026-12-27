/* Free memory given back to the system: malloc_trim(0) (glibc) releases the free pages of every malloc arena, where
   the OCaml runtime's large blocks (over 128 words) come from and go back to when the collector frees them; with
   several domains the arenas keep those pages resident long after (a load of 2 million passages: 400 MB more resident
   than the heap at its top). Nothing elsewhere (another libc). Called after a full collection (Sbuild.tidy). It may take
   tens of milliseconds: the runtime is given back meanwhile, so that no other domain waits for this one to collect. */

#define CAML_NAME_SPACE
#include <caml/mlvalues.h>
#include <caml/signals.h>
#ifdef __GLIBC__
#include <malloc.h>
#endif

value cepheus_malloc_trim(value unit) {
  (void)unit;
#ifdef __GLIBC__
  caml_enter_blocking_section();
  malloc_trim(0);
  caml_leave_blocking_section();
#endif
  return Val_unit;
}
