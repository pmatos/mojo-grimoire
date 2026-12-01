def scale(var len: Int, max: Int) -> Int:
    len = len * 2
    return len + max

def main():
    var min = 1
    min += 2
    print(scale(min, 4))
