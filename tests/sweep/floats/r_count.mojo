def main():
    var n = 0
    for x in range(0.1, 1.0, 0.3):
        print(x)
    for x in range(Float16(0), Float16(1), Float16(0.3)):
        print(x)
    for x in range(BFloat16(0), BFloat16(1), BFloat16(0.3)):
        print(x)
    for x in range(1.0, 2.0, 0.0):
        n += 1
    print(n)
