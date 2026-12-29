#include <stddef.h>

_Static_assert(sizeof(accord_record_Frame) == 5, "expected packed Frame");
_Static_assert(offsetof(accord_record_Frame, value) == 1, "expected value after tag");

accord_record_Frame accord_host_echo(accord_record_Frame frame) {
    fputs("echo\n", stderr);
    return frame;
}
