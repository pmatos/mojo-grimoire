def show(a: Int16, b: Int16):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(-32768, 32767)
    show(-1, 5)
    show(90, 15)
    show(0, -1)
    show(-86, 51)
