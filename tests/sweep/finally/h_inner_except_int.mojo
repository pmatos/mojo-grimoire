def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f(n: Int) -> Int:
    var i = n
    try:
        try:
            _ = bad()
        except:
            print("handler")
            return i
    finally:
        print("read", i)
    return i + 1


def main():
    print("got", f(2))
    print("end")
