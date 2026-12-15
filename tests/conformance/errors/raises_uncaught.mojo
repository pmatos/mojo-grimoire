def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def main() raises:
    print("before")
    print(boom(0))
