def zero(mut i: Int) -> Int:
    i = 0
    return 5

def main():
    var k = 7
    var i = 1
    k[i] += zero(i)
    print(k)
