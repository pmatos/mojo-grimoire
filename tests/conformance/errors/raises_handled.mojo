def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def main():
    try:
        print(boom(0))
    except e:
        print(e)
    finally:
        print(7)
