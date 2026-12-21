def f(o: Optional[Int]):
    print("optional")


def f(n: Int):
    print("int")


def main():
    f(3)
    f(None)
    f(Optional[Int](3))
