def f(k: Int) -> Int:
    var x: Int
    try:
        x = 2
        if k == 1:
            return 1
    finally:
        print("read", x)
    return 0


def main():
    print("got", f(1))
    print("got", f(0))
    print("end")
