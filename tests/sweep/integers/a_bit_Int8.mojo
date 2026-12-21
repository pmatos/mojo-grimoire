def show(a: Int8, b: Int8):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(-128, 127)
    show(-1, 5)
    show(90, 15)
    show(0, -1)
    show(-86, 51)
