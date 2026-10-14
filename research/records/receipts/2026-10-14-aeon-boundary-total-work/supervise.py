from pathlib import Path
import json, os, resource, subprocess, time
p=Path(__file__).resolve().parent
t=time.monotonic_ns()
proc=subprocess.Popen(['python3','-B',str(p/'run.py')],cwd=p)
_,status,usage=os.wait4(proc.pid,0)
proc.returncode=os.waitstatus_to_exitcode(status)
span=time.monotonic_ns()-t
r={'exit':proc.returncode,'runner_process_wall_ns':span,'peak_runner_subtree_KiB':usage.ru_maxrss,'boundary':'starts before runner creation and ends after runner process exits; includes runner final source/log binding and RESULT/reservation/output emission. Excludes this supervisor final resource serialization/output and agent/model time.'}
(p/'SUPERVISOR_RESULT.json').write_text(json.dumps(r,indent=2)+'\n')
print('supervisor_terminal '+json.dumps(r),flush=True)
raise SystemExit(proc.returncode)
