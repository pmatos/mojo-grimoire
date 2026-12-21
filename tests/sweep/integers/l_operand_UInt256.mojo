def main():
    var n: UInt256 = 7
    print(2 ** n, 1 << n, 255 >> n)
    print(n + 250, 250 + n, n * 40, 40 * n)
    print(n - 10, 10 - n, 300 // n, n % 300)
    print(n == 263, n < 300, 300 > n, n != 7)
