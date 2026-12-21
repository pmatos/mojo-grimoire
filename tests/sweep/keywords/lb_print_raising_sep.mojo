def s() raises -> String:
    raise Error("x")


def main():
    try:
        print("hello", sep=s())
    except:
        print("h")
