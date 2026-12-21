def main():
    var s: UInt8 = 0
    for _ in range(300):
        s += 1
    var t: Int16 = 0
    for i in range(200):
        t += Int16(i) * 3
    print(s, t)
