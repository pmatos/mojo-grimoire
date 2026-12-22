def f(n: Int) -> Int:
    var i = n
    try:
        if n == 5:
            print("ret")
            return i
        print("on")
    finally:
        print("read", i)
    return i + 1


def main():
    print("got", f(2))
    print("got", f(5))
    print("end")
