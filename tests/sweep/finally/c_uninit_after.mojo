def f(k: Int) -> Int:
    var x: Int
    try:
        if k == 1:
            return 1
        x = 2
    finally:
        print("fin")
    print("read", x)
    return 0


def main():
    print("got", f(1))
    print("got", f(0))
    print("end")
