def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f(n: Int) -> Int:
    var i = n
    try:
        if n == 5:
            _ = bad()
    except:
        print("handler")
    else:
        print("else")
        return i
    finally:
        print("read", i)
    return i + 1


def main():
    print("got", f(2))
    print("got", f(5))
    print("end")
