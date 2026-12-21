def show(a: Int16, b: Int16):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(-32768, 32767)
    show(32767, -32768)
    show(-1, 0)
    show(5, 5)
    show(-32768, -32768)
