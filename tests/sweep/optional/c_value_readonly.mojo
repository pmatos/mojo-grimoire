def f(o: Optional[Int]):
    o.value() = 3
    print(o)


def main():
    f(1)
