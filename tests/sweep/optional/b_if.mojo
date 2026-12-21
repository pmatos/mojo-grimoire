def f(o: Optional[Int]):
    if o:
        print("full")
    else:
        print("empty")


def main():
    f(0)
    f(None)
