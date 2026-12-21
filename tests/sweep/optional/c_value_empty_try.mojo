def f() raises:
    var o: Optional[Int] = None
    print(o.value())


def main():
    try:
        f()
    except e:
        print("caught")
