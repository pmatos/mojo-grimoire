def f(o: Optional[Int]):
    if o.value():
        print("nonzero")
    else:
        print("zero")


def main():
    f(0)
    f(3)
