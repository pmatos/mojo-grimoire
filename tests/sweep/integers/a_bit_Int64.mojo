def show(a: Int64, b: Int64):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(-9223372036854775808, 9223372036854775807)
    show(-1, 5)
    show(90, 15)
    show(0, -1)
    show(-86, 51)
