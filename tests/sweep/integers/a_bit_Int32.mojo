def show(a: Int32, b: Int32):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(-2147483648, 2147483647)
    show(-1, 5)
    show(90, 15)
    show(0, -1)
    show(-86, 51)
