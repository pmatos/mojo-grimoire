def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def main():
    try:
        print(boom(2))
    except:
        print(3)
    else:
        print(4)
    finally:
        print(5)
