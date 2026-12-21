def show(a: UInt8, b: UInt8):
    print(a // b, a % b)


def main():
    show(7, 2)
    show(6, 3)
    show(255, 3)
    show(0, 5)
    show(255, 255)
    show(5, 9)
    show(255, 1)
