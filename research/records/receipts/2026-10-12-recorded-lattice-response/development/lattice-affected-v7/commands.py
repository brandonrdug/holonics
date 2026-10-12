import subprocess,time
commands=[['cargo', 'check', '--workspace', '--all-targets'], ['cargo', 'test', '-p', 'holonics', '--lib', 'recorded', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'source_scope', '--', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'prepared_tests', '--', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--test', 'recorded_input', '--', '--test-threads=4']]
for command in commands:
 start=time.monotonic_ns();print("stage start "+" ".join(command),flush=True);rc=subprocess.call(command);print("stage exit "+str(rc)+" wall_ns "+str(time.monotonic_ns()-start),flush=True)
 if rc: raise SystemExit(rc)
