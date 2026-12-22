def f() -> Int:
    var x: Int = 1
    try:
        print("try")
        return x^
    finally:
        print("fin")


def main():
    var g = f()
    print("got", g)
    print("end")
