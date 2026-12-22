def f(k: Int) -> Int:
    try:
        if k == 1:
            return 1
        else:
            return 2
    finally:
        print("fin")


def main():
    print("got", f(1))
    print("end")
