import subprocess,time
commands=[['cargo', 'check', '--workspace', '--all-targets'], ['cargo', 'test', '-p', 'holonics', '--lib', 'shared_image_tests', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'hnn::word::variation', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'recorded', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'packet_phase_', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--test', 'recorded_input', '--', '--nocapture', '--test-threads=4']]
for command in commands:
 s=time.monotonic_ns();print("stage start "+" ".join(command),flush=True);r=subprocess.call(command);print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True)
 if r:raise SystemExit(r)
