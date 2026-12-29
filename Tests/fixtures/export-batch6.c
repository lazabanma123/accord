#include "step.h"
#include "synth.h"
#include <assert.h>
#include <stdio.h>

/* The header must declare the adapter before the consumer supplies it. */
_Static_assert(_Generic(&accord_host_controls, int32_t (*)(void): 1, default: 0),
               "missing or incorrect controls prototype");
static int calls;
int32_t accord_host_controls(void) {
    return ++calls == 1 ? 1764 : 289;
}

int main(void) {
    assert(step(run_synth()) == 42);
    assert(step(run_synth()) == 17);
    assert(step(0) == 0);
    assert(calls == 2);
    puts("PASS G4Batch6: 42, 17, 0 / 2 controls");
    return 0;
}
