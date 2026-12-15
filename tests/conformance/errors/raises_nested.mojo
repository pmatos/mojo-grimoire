def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def main():
    try:
        try:
            print(boom(0))
        except e:
            print("inner", e)
            raise
        finally:
            print(1)
    except err:
        print("outer", err)
