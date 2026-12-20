def show[T: Writable](x: T):
    print(x)


def main():
    show(3)
    show(True)
    show[Int](5)
