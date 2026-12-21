def f(o: Optional[Int]):
    print(o)


def main():
    f(3)
    f(None)
    f(Optional[Int](4))
