def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f() raises -> Int:
    var i = 3
    try:
        return i
    finally:
        print("read", i)
        _ = bad()


def main():
    try:
        print("got", f())
    except:
        print("caught")
    print("end")
