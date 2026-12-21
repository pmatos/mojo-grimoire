def main():
    var s = 0.0
    for _ in range(10):
        s += 0.1
    var t = Float32(0)
    for _ in range(10):
        t += 0.1
    print(s, t, s == 1.0)
