def show(a: UInt8, b: UInt8):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(255, 0)
    show(255, 5)
    show(90, 15)
    show(0, 255)
    show(170, 51)
