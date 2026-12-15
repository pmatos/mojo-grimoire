def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def main():
    try:
        print(boom(0))
    finally:
        print(1)
