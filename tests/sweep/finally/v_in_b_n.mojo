def f() -> Int:
    var y: Int = 1
    ref x = y
    try:
        print("try")
        return x
    finally:
        print("fin")


def main():
    var g = f()
    print("got", g)
    print("end")
