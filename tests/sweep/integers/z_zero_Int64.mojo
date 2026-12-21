def show(a: Int64, b: Int64):
    print(a // b, a % b)


def main():
    show(7, 0)
    show(0, 0)
    show(9223372036854775807, 0)
