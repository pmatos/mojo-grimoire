def f(var o: Optional[Int]) raises:
    o[] = 4
    print(o)


def main():
    try:
        f(3)
        f(None)
    except e:
        print("caught", e)
