def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f(k: Int) -> Int:
    try:
        if k == 1:
            _ = bad()
        return 1
    except:
        return 2
    finally:
        print("fin")


def main():
    print("got", f(1))
    print("got", f(0))
    print("end")
