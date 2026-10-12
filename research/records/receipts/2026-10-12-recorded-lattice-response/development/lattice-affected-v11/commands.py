import subprocess,time
commands=[['bash', 'tools/gate.sh'], ['cargo', 'test', '-p', 'holonics', '--lib', 'recorded', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--test', 'recorded_input', '--', '--nocapture', '--test-threads=4']]
for command in commands:
 start=time.monotonic_ns();print("stage start "+" ".join(command),flush=True);rc=subprocess.call(command);print("stage exit "+str(rc)+" wall_ns "+str(time.monotonic_ns()-start),flush=True)
 if rc: raise SystemExit(rc)
