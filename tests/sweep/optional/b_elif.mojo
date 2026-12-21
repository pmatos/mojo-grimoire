def f(o: Optional[Int], p: Optional[Int]):
    if o:
        print("first")
    elif p:
        print("second")
    else:
        print("none")


def main():
    f(1, 2)
    f(None, 2)
    f(None, None)
