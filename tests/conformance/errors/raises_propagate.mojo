def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def forward() raises -> Int:
    try:
        return boom(0)
    finally:
        print(3)

def main():
    try:
        print(forward())
    except e:
        print(e)
