def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def main():
    var g = boom
    try:
        print(g(0))
    except:
        print(1)
