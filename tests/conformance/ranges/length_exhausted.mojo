def main():
    var r = range(4)
    try:
        print(len(r), next(r), len(r))
        for i in range(4):
            print(len(r), next(r), len(r))
    except err:
        print(err, r.__len__())
