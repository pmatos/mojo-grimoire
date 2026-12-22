def f(k: Int) -> Int:
    var x: Int
    try:
        return 1
    finally:
        print(x)
    var y: Int = "s"
    return 2


def main():
    print("got", f(1))
    print("end")
