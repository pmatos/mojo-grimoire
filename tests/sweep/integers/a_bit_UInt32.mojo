def show(a: UInt32, b: UInt32):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(4294967295, 0)
    show(4294967295, 5)
    show(90, 15)
    show(0, 4294967295)
    show(170, 51)
