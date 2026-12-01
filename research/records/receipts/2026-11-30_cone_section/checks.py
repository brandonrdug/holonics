import math, cmath
# 1. Doppler conic: D(theta) = 1/(gamma(1 - beta cos theta)) plotted by direction lies on (x - gamma beta)^2/gamma^2 + y^2 = 1
for beta in (0.3, 0.6, 0.9):
    g = 1/math.sqrt(1-beta*beta); worst = 0
    for i in range(360):
        t = 2*math.pi*i/360; r = 1/(g*(1-beta*math.cos(t)))
        x, y = r*math.cos(t), r*math.sin(t)
        worst = max(worst, abs((x-g*beta)**2/g**2 + y*y - 1))
    print(f"Doppler conic beta={beta}: gamma={g:.6f}, forward {1/(g*(1-beta)):.6f} = sqrt((1+b)/(1-b)) {math.sqrt((1+beta)/(1-beta)):.6f}, max deviation {worst:.2e}")
# 2. Kepler hodograph: integrate an orbit (mu = 1) and read the velocities against the circle
mu = 1.0; x, y, vx, vy = 1.0, 0.0, 0.0, 1.2      # perihelion on +x
h = x*vy - y*vx; e = h*h/(mu*x) - 1                  # r_p = p/(1+e), p = h^2/mu
def acc(x, y):
    r3 = (x*x+y*y)**1.5; return -mu*x/r3, -mu*y/r3
dt = 1e-4; worst = 0
for n in range(200000):
    ax, ay = acc(x, y)
    k1 = (vx, vy, ax, ay)
    a2 = acc(x+dt/2*k1[0], y+dt/2*k1[1]); k2 = (vx+dt/2*k1[2], vy+dt/2*k1[3], *a2)
    a3 = acc(x+dt/2*k2[0], y+dt/2*k2[1]); k3 = (vx+dt/2*k2[2], vy+dt/2*k2[3], *a3)
    a4 = acc(x+dt*k3[0], y+dt*k3[1]); k4 = (vx+dt*k3[2], vy+dt*k3[3], *a4)
    x += dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); y += dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
    vx += dt/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2]); vy += dt/6*(k1[3]+2*k2[3]+2*k3[3]+k4[3])
    if n % 1000 == 0:
        worst = max(worst, abs(math.hypot(vx, vy - e*mu/h) - mu/h))
print(f"Kepler hodograph: e={e:.4f}, radius mu/h={mu/h:.6f}, centre (0, {e*mu/h:.6f}), max deviation over 20 time units {worst:.2e}")
# 3. Ring modes: the 6-ring's adjacency against 2 cos(2 pi k / 6); shells fill 2, 6, 10, ... = 4m + 2
N = 6
for k in range(N):
    w = cmath.exp(2j*math.pi*k/N)
    v = [w**j for j in range(N)]
    Av = [v[(j+1) % N] + v[(j-1) % N] for j in range(N)]
    lam = Av[0]/v[0]
    assert all(abs(Av[j]-lam*v[j]) < 1e-12 for j in range(N))
    print(f"ring N=6 mode k={k}: factor {lam.real:+.6f} = 2cos(2pi k/6) {2*math.cos(2*math.pi*k/N):+.6f}")
print("closed shells (k = 0, then pairs +-1, +-2, ...):", [2*(2*m+1) for m in range(4)])
# 4. Jeans length (sound 200 m/s, density 1e-17 kg/m^3: a cold molecular cloud's order)
G = 6.674e-11; c = 200.0; rho = 1e-17
lj = c*math.sqrt(math.pi/(G*rho))
print(f"Jeans length at c=200 m/s, rho=1e-17 kg/m^3: {lj:.3e} m = {lj/9.461e15:.2f} light years")
