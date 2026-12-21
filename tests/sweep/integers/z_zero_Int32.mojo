def show(a: Int32, b: Int32):
    print(a // b, a % b)


def main():
    show(7, 0)
    show(0, 0)
    show(2147483647, 0)
