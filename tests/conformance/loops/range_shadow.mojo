def main():
    var i = 3
    var count = 0
    for i in range(1, i + 1):
        for i in range(i):
            if i == 1:
                continue
            count += i
        print("outer", i, count)
    for range in range(i):
        print(range)
    print(i)
