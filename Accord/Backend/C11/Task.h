/* A typed job embeds this header first, followed by its argument snapshots.
   The worker seals the fields into its owner's cell before join returns. */
struct ac_task {
    ac_thread thread;
    ac_code worker;
    ac_value input, answer;
    void (*typed)(struct ac_task *, ac_cell *);
    ac_cell *result;
#ifdef ACCORD_AUDIT
    size_t allocations, releases, records;
#endif
};

static inline void ac_task_run(void *context) {
    struct ac_task *job = context;
    if (job->typed) job->typed(job, job->result);
    else {
        job->answer = job->worker(&job->input);
        if (!ac_plain_number(job->answer)) ac_fail("TASK_RESULT");
    }
#ifdef ACCORD_AUDIT
    /* Net changes may be negative when a record comes from the parent.
       Unsigned deltas combine modulo SIZE_MAX + 1 at the join. */
    job->records = ac_records;
    job->allocations = ac_allocations;
    job->releases = ac_releases;
#endif
}

static inline ac_cell *ac_task_submit(struct ac_task *job, ac_cell *cell) {
    job->result = cell;
    cell->task = job;
    if (!ac_thread_start(&job->thread, ac_task_run, job)) {
        cell->task = NULL;
        free(job);
        ac_free(cell);
        ac_fail("TASK_START");
    }
    return cell;
}

static inline ac_cell *ac_task_start(ac_value fn, const ac_cell *input, ac_cell *owned) {
    if (!fn.record || !fn.record->code || fn.record->arity != 1 || fn.record->count ||
        !input || !ac_plain_number(input->value) || input->task) ac_fail("TASK_INPUT");
    ac_cell *cell = owned ? owned : ac_new(ac_num(0, 0));
    struct ac_task *job = malloc(sizeof *job);
    if (!job) ac_fail("OOM");
    *job = (struct ac_task){.worker = fn.record->code, .input = input->value};
    ac_drop(fn);
    return ac_task_submit(job, cell);
}

static inline ac_value ac_task_wait(ac_cell *cell) {
    if (!cell || !cell->task) ac_fail("TASK_HANDLE");
    struct ac_task *job = cell->task;
    if (!ac_thread_join(&job->thread)) ac_fail("TASK_JOIN");
    ac_value answer = job->answer;
#ifdef ACCORD_AUDIT
    ac_allocations += job->allocations;
    ac_releases += job->releases;
    ac_records += job->records;
#endif
    cell->task = NULL;
    free(job);
    return answer;
}
