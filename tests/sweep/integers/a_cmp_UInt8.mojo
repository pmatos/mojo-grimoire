def show(a: UInt8, b: UInt8):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(0, 255)
    show(255, 0)
    show(5, 5)
    show(255, 255)
    show(127, 128)
