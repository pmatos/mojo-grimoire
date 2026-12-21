def f(o: Optional[Int]) raises:
    print(o[])


def main():
    try:
        f(3)
        f(None)
    except e:
        print("caught", e)
