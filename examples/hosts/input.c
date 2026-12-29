/* The sample prints the first input byte as a number, or -1 on EOF. */
int32_t accord_host_read_input(void) {
    int c = getchar();
    if (c == EOF && ferror(stdin)) exit(EXIT_FAILURE);
    return c == EOF ? -1 : (int32_t)c;
}
