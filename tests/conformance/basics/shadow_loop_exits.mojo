def main():
    var x = 5
    var i = 0
    while i < 4:
        i += 1
        var x = x + i
        if i == 2:
            continue
        print(x)
        if i == 3:
            break
    print(x)
