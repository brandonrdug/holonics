"""Run the K4 read, tee its output to a log, and stop early when a tick passes its per-hypothesis bound."""
import re, resource, subprocess, sys, time
log, bound_ms, argv = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
start = time.monotonic_ns()
child = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
pattern = re.compile(r"§k4 tick (\d+) met by (\d+) hypotheses; (\d+) ms")
stopped = None
with open(log, "w") as out:
    for line in child.stdout:
        out.write(line); out.flush()
        m = pattern.search(line)
        if m and int(m.group(3)) > bound_ms * int(m.group(2)):
            stopped = f"tick {m.group(1)}: {m.group(3)} ms over {bound_ms} ms per hypothesis x {m.group(2)}"
            child.kill()
            break
    code = child.wait()
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    out.write(f"k4run exit {code} early_stop {stopped} wall_ns {time.monotonic_ns() - start} peak_rss_kib {ru.ru_maxrss}\n")
print(f"k4run exit {code} early_stop {stopped} wall_ns {time.monotonic_ns() - start} peak_rss_kib {ru.ru_maxrss}")
