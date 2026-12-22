def f() -> Int:
    var x: Int
    try:
        return 1
    finally:
        print("fin")
    print(x)
    return 2


def main():
    print("got", f())
    print("end")
